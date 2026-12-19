import {Resolver} from 'did-resolver';
import * as WebDid from 'web-did-resolver';
import {DidWeb} from '@web5/dids';
import {readFileSync} from 'fs';
const v=n=>JSON.parse(readFileSync(`./node_modules/${n}/package.json`)).version;
console.log("web-did-resolver",v('web-did-resolver'),"did-resolver",v('did-resolver'),"@web5/dids",v('@web5/dids'));
let served=null, log=[];
const fakeFetch=async(url)=>{ log.push(String(url)); if(!served) return {status:404,statusText:'none',json:async()=>{throw new Error('x')},text:async()=>''};
  const body=JSON.stringify(typeof served==='function'?served(String(url)):served);
  return {status:200,ok:true,statusText:'OK',headers:new Headers({'content-type':'application/json'}),json:async()=>JSON.parse(body),text:async()=>body,clone(){return this;}}; };
globalThis.fetch=fakeFetch;   // no network: both resolvers get their document from here
const wdr=new Resolver(WebDid.getResolver({fetch:fakeFetch}));
const run=async(did,doc)=>{
  served=doc; 
  let a; log=[]; try{const r=await wdr.resolve(did); a=`error=${r.didResolutionMetadata?.error||'none'} url=${log[0]||'(no request)'}`;}catch(e){a='THROWS '+e.message.slice(0,60)+' url='+(log[0]||'(none)')}
  let b; log=[]; try{const r=await DidWeb.resolve(did); b=`error=${r.didResolutionMetadata?.error||'none'} url=${log[0]||'(no request)'}`;}catch(e){b='THROWS '+e.message.slice(0,60)+' url='+(log[0]||'(none)')}
  return [a,b];
};
const echoDoc=(did)=>({"@context":["https://www.w3.org/ns/did/v1"],"id":did});
console.log("\n#### O19: which identifiers are accepted and which URL is built (document served with matching id)");
for (const d of ["did:web:example.com","did:web:example.com:user:alice","did:web:example.com%3A3000:user:alice","did:web:example.com:","did:web:example.com::alice","did:web:example.com:a%2Fb","did:web:example.com:..:secret","did:web:EXAMPLE.com","did:web:example.com:a:B"]) {
  const [a,b]=await run(d,echoDoc(d)); console.log(d.padEnd(40),"\n   web-did-resolver:",a,"\n   @web5/dids      :",b);
}
