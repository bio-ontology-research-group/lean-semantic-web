// small local test server: /doc has the inbox ONLY in a Link header (body has none);
// /docbody has the inbox ONLY in the body; every request is logged
import http from 'node:http';
const port = +process.argv[2];
http.createServer((req,res)=>{
  console.error(`SERVER saw: ${req.method} ${req.url} Accept=${req.headers.accept||'-'}`);
  if (req.url.startsWith('/doc')) {
    const h = {'Content-Type':'application/ld+json'};
    if (req.url.startsWith('/doc-linkonly')) h['Link']=`<http://localhost:${port}/inbox/>; rel="http://www.w3.org/ns/ldp#inbox"`;
    res.writeHead(200,h);
    if (req.method!=='HEAD') res.end(JSON.stringify({"@context":{"ex":"http://example.org/"},"@id":`http://localhost:${port}${req.url.split('#')[0]}`,"ex:title":"no inbox in this body"}));
    else res.end();
  } else { res.writeHead(404); res.end(); }
}).listen(port);
