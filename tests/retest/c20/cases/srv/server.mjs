import http from 'http'; import https from 'https'; import fs from 'fs';
const [,, pA, pB]=process.argv;
const doc=JSON.stringify({"@context":["https://www.w3.org/ns/did/v1"],"id":"did:web:localhost%3A"+pB+":ok","verificationMethod":[]});
const h=(req,res)=>{
  if(req.url.startsWith('/ok')){res.writeHead(200,{'content-type':'application/json'});res.end(doc);}
  else if(req.url.startsWith('/bad')){res.writeHead(200,{'content-type':'application/json'});res.end('{"id": ');}
  else if(req.url.startsWith('/html')){res.writeHead(200,{'content-type':'text/html'});res.end('<html>not a document</html>');}
  else {res.writeHead(404,{'content-type':'text/plain'});res.end('nope');}
};
http.createServer(h).listen(+pA,'127.0.0.1');
https.createServer({key:fs.readFileSync('key.pem'),cert:fs.readFileSync('cert.pem')},h).listen(+pB,'127.0.0.1');
console.log('listening',pA,pB);
