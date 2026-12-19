import {Resolver} from 'did-resolver'; import {getResolver} from 'web-did-resolver'; import jsonld from 'jsonld';
const [,, PA,PB,PC]=process.argv;
const r=new Resolver(getResolver());
for (const [label,path,port] of [["200 valid","ok",PB],["404","missing",PB],["200 broken JSON","bad",PB],["200 HTML","html",PB],["unreachable port","ok",PC]]) {
  const did=`did:web:localhost%3A${port}:${path}`;
  try { const x=await r.resolve(did); console.log("web-did-resolver",label.padEnd(16),"->",x.didDocument?"document returned":"didDocument null","| error:",x.didResolutionMetadata.error||"none","|",(x.didResolutionMetadata.message||"").slice(0,70)); }
  catch(e){ console.log("web-did-resolver",label.padEnd(16),"-> THROWS",e.message.slice(0,80)); }
}
for (const [label,path,port] of [["200 valid","ok",PA],["404","missing",PA],["200 broken JSON","bad",PA],["200 HTML","html",PA],["unreachable port","ok",PC]]) {
  const url=`http://127.0.0.1:${port}/${path}/did.json`;
  try { const x=await jsonld.documentLoader(url); console.log("jsonld.js documentLoader",label.padEnd(16),"-> returned document, type",typeof x.document); }
  catch(e){ console.log("jsonld.js documentLoader",label.padEnd(16),"-> THROWS",(e.name+": "+e.message).slice(0,90)); }
}
