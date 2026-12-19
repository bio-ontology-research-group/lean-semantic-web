// mock inbox answering 201 in two ways: (a) Location header (3.3.1), (b) only a Link header with rel="Location" (literal 3.2 wording)
import http from 'node:http';
http.createServer((req,res)=>{
  let b=''; req.on('data',d=>b+=d); req.on('end',()=>{
    if (req.url==='/a') { res.writeHead(201,{'Location':'http://localhost:3841/n/1'}); res.end(); }
    else { res.writeHead(201,{'Link':'<http://localhost:3841/n/1>; rel="Location"'}); res.end(); }
  });
}).listen(3841);
