import http from 'node:http';
const html = (hub,self)=>`<!DOCTYPE html><html><head>${hub?`<link rel="hub" href="${hub}">`:''}${self?`<link rel="self" href="${self}">`:''}</head><body>x</body></html>`;
const P = {
 // A: header names hub only; document names another hub and a self
 '/A': {link:['<https://hub-header.example/>; rel="hub"'], body: html('https://hub-doc.example/','http://localhost:18795/A-self')},
 // B: header names self only; document names hub and self
 '/B': {link:['<http://localhost:18795/B-header-self>; rel="self"'], body: html('https://hub-doc.example/','http://localhost:18795/B-doc-self')},
 // C: header complete (hub+self), document differs
 '/C': {link:['<https://hub-header.example/>; rel="hub"','<http://localhost:18795/C-header-self>; rel="self"'], body: html('https://hub-doc.example/','http://localhost:18795/C-doc-self')},
 // D: no header, document has hub only
 '/D': {link:[], body: html('https://hub-doc.example/',null)},
};
http.createServer((q,r)=>{const p=P[q.url]; if(!p){r.writeHead(404);r.end();return;}
 r.writeHead(200,{'Content-Type':'text/html; charset=utf-8', ...(p.link.length?{Link:p.link}:{})}); r.end(p.body);}).listen(18795,'127.0.0.1');
