// usage: node o21-coap.cjs PORT   (binding-coap 0.9.2 client against a local coap 1.6.0 server on 127.0.0.1)
const coap=require('coap'); const CoapClient=require('@node-wot/binding-coap/dist/coap-client').default;
const port=+process.argv[2]; const log=[];
const server=coap.createServer((req,res)=>{ const obs=req.headers['Observe']; log.push(`${req.method} ${req.url}${obs!==undefined?' (Observe='+obs+')':''}`); res.end('x'); });
const {Content}=require('@node-wot/core');
const H=`coap://127.0.0.1:${port}`;
// forms of Example 68, left tab (without methodName) / right tab, hrefs pointed at the local server (coap instead of coaps, no DTLS)
const tabs={
 'tab "MyLampThing" (as printed first)': {prop:{href:H+'/status'}, act:{href:H+'/toggle'}, ev:{href:H+'/oh','cov:methodName':'GET',subprotocol:'cov:observe'}},
 'tab "with Default Values" (as printed second)': {prop:{op:'readproperty',href:H+'/status','cov:methodName':'GET',contentType:'application/json'}, act:{href:H+'/toggle','cov:methodName':'POST',op:'invokeaction',contentType:'application/json'}, ev:{href:H+'/oh',subprotocol:'cov:observe',op:['subscribeevent','unsubscribeevent'],contentType:'application/json'}},
 'variant: methodName set to DELETE on property and action': {prop:{href:H+'/status','cov:methodName':'DELETE'}, act:{href:H+'/toggle','cov:methodName':'DELETE'}, ev:{href:H+'/oh'}},
};
server.listen(port,'127.0.0.1',async()=>{
  const c=new CoapClient();
  for(const [name,f] of Object.entries(tabs)){
    log.length=0;
    await c.readResource(f.prop); await c.invokeResource(f.act, new Content('application/json', require('stream').Readable.from(Buffer.from('{}'))));
    const sub=await c.subscribeResource(f.ev,()=>{},()=>{},()=>{}); await new Promise(r=>setTimeout(r,300)); try{sub.unsubscribe&&sub.unsubscribe()}catch(e){}
    console.log('== '+name); log.forEach(l=>console.log('  server received:',l));
  }
  process.exit(0);
});
