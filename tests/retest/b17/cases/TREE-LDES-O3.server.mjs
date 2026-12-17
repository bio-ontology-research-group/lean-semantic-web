// Tiny LDES: root -(LessThan 2024-06-01)-> p2 -(GreaterThanOrEqual 2025-01-01)-> p3.
// p2 holds a member of 2024-03; p3 holds a member of 2025-02, which the guarantee of the root relation
// would, if it covers the whole subtree, rule out (it says: everything below p2 is before 2024-06-01).
import http from 'node:http';
const P = process.env.PORT || 18921, B = `http://127.0.0.1:${P}`;
const pre = `@prefix tree: <https://w3id.org/tree#> . @prefix ldes: <https://w3id.org/ldes#> . @prefix ex: <http://example.org/> . @prefix dct: <http://purl.org/dc/terms/> . @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n`;
const stream = `<${B}/stream> a ldes:EventStream ; tree:view <${B}/root> ; ldes:timestampPath dct:created .\n`;
const routes = {
 '/stream': pre + stream,
 '/root': pre + stream + `<${B}/root> a tree:Node ; tree:relation [ a tree:LessThanRelation ; tree:node <${B}/p2> ; tree:path dct:created ; tree:value "2024-06-01T00:00:00Z"^^xsd:dateTime ] .\n`,
 '/p2': pre + stream + `<${B}/p2> a tree:Node ; tree:relation [ a tree:GreaterThanOrEqualToRelation ; tree:node <${B}/p3> ; tree:path dct:created ; tree:value "2025-01-01T00:00:00Z"^^xsd:dateTime ] .\n<${B}/stream> tree:member ex:m2 .\nex:m2 dct:created "2024-03-01T00:00:00Z"^^xsd:dateTime .\n`,
 '/p3': pre + stream + `<${B}/p3> a tree:Node .\n<${B}/stream> tree:member ex:m3 .\nex:m3 dct:created "2025-02-01T00:00:00Z"^^xsd:dateTime .\n`,
};
http.createServer((q, r) => { const b = routes[q.url]; console.error('REQUEST', q.method, q.url, b ? 200 : 404);
  if (!b) { r.writeHead(404); return r.end(); }
  r.writeHead(200, { 'content-type': 'text/turtle', 'cache-control': 'no-store' }); r.end(b); }).listen(P, '127.0.0.1');
