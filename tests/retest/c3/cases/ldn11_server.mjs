// raw TCP server: /literal sends Example 4 of WebSub 4.1 exactly as printed (blank line after Content-type);
// /fixed sends the same without the blank line.
import net from 'node:net';
const body = '{\n  "items": [...]\n}\n';
net.createServer(s=>{
  s.once('data', d=>{
    const path = d.toString().split(' ')[1];
    const nl = '\r\n';
    const head = 'HTTP/1.1 200 OK'+nl+'Content-type: application/json'+nl;
    const links = 'Link: </feed-de.json>; rel="self"'+nl+'Link: <https://hub.example.com/>; rel="hub"'+nl;
    const out = path==='/literal' ? head+nl+links+nl+body : head+links+'Content-Length: '+body.length+nl+'Connection: close'+nl+nl+body;
    s.end(path==='/literal' ? out.replace(nl+nl+links, nl+nl+links) : out);
  });
}).listen(3851);
