const base="did:example:123456789abcdefghi";
const refs=["#key-1","?service=files","/path","key-1","../x","path/to","//auth/x"];
for (const r of refs){ try{ console.log(JSON.stringify(r),"WHATWG URL ->",new URL(r,base).href);}catch(e){console.log(JSON.stringify(r),"WHATWG URL throws:",e.code||e.message);} }
import jsonld from 'jsonld';
const doc={"@context":{"@vocab":"https://example.org/v#","authentication":{"@id":"https://example.org/v#auth","@type":"@id","@container":"@set"}},"@id":base,"authentication":refs};
const ex=await jsonld.expand(doc,{base});
console.log("jsonld.js",jsonld.version||'', JSON.stringify(ex[0]["https://example.org/v#auth"].map(x=>x["@id"])));
