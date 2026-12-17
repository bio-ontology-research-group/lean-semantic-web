// Tiny static server for NWX-19: serves Turtle documents; PORT env; routes below.
import http from 'node:http';
const P = process.env.PORT || 8765, B = `http://localhost:${P}`;
const pre = `@prefix tree: <https://w3id.org/tree#> . @prefix ldes: <https://w3id.org/ldes#> . @prefix ex: <http://example.org/> . @prefix dct: <http://purl.org/dc/terms/> .\n`;
const root = `${pre}<${B}/root> a tree:Node .\n<${B}/stream> a ldes:EventStream ; tree:member ex:m1 .\nex:m1 dct:created "2024-01-01T00:00:00Z" .\n`;
const routes = {
  // case A: I = /overview, a page with exactly one tree:view whose subject (/stream) is not I and whose object (/root) is not the page
  '/overview': `${pre}<${B}/stream> a ldes:EventStream ; tree:view <${B}/root> .\n`,
  // case B (control, pattern 2 of 3.1): I = /stream, "I tree:view ?o"
  '/stream': `${pre}<${B}/stream> a ldes:EventStream ; tree:view <${B}/root> .\n`,
  '/root': root,
};
http.createServer((q, r) => {
  const b = routes[q.url]; console.error(q.method, q.url, b ? 200 : 404);
  if (!b) { r.writeHead(404); return r.end(); }
  r.writeHead(200, { 'content-type': 'text/turtle', 'cache-control': 'no-store' }); r.end(b);
}).listen(P);
