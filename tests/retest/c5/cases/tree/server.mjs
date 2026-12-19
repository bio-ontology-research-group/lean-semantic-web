// static server: serves files below DIR by URL path; .ttl as text/turtle, .trig as application/trig; PORT env
import http from 'node:http'; import fs from 'node:fs'; import path from 'node:path';
const DIR = process.argv[2], P = process.env.PORT || 3157;
http.createServer((q, r) => {
  const f = path.join(DIR, q.url.split('?')[0]);
  if (!f.startsWith(DIR) || !fs.existsSync(f) || fs.statSync(f).isDirectory()) { console.error(q.method, q.url, 404); r.writeHead(404); return r.end(); }
  console.error(q.method, q.url, 200);
  r.writeHead(200, { 'content-type': f.endsWith('.trig') ? 'application/trig' : 'text/turtle', 'cache-control': 'no-store' }); r.end(fs.readFileSync(f));
}).listen(P);
