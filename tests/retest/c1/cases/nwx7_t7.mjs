import { createHmac } from "node:crypto";
const topic="https://pub.example/feed", hub="https://hub.example/";
const body='{"hello":"world"}';
const sig=(secret,alg="sha256")=>`${alg}=`+createHmac(alg,secret).update(body).digest("hex");
const mk=(url,hdr)=>new Request(url,{method:"POST",headers:{"content-type":"application/json",...hdr},body});
const cases=[["valid signature",s=>sig(s)],["WRONG signature (right algorithm, wrong secret)",s=>sig("not-the-secret")],["signature header missing",null]];

console.log("### @sdxc/websub 2026.12.15");
{ const {verifyDelivery,received}=await import("@sdxc/websub/subscriber");
  const secret="s3cret";
  for(const [n,f] of cases){
    const r=await verifyDelivery(mk("https://me.example/cb/abc", f?{"x-hub-signature":f(secret)}:{}),secret);
    const resp=received();
    console.log(`${n}: verifyDelivery ok=${!(r&&r.error)} ${r&&r.error?("error="+r.error.name+"/"+r.error.reason):""} -> HTTP ${resp.status} (recommended reply: received())`);
  } }

console.log("\n### @pubmahub/websub 0.1.1");
{ const {handleDelivery}=await import("@pubmahub/websub");
  const secret="s3cret", now=new Date("2026-12-19T00:00:00Z");
  const st={v:1,rev:1,callbackId:"abc",callback:"https://me.example/cb/abc",topic,hub,active:{secret,confirmedAt:"2026-12-18T00:00:00Z",expiresAt:"2026-12-30T00:00:00Z"}};
  for(const [n,f] of cases){
    const o=await handleDelivery(mk(st.callback,f?{"x-hub-signature":f(secret)}:{}),st,now,{maxBytes:1e6});
    console.log(`${n}: HTTP ${o.response.status}, result=${JSON.stringify({kind:o.result.kind,reason:o.result.reason})}`);
  }
  const o=await handleDelivery(mk("https://me.example/cb/zzz",{"x-hub-signature":sig(secret)}),null,now,{maxBytes:1e6});
  console.log(`delivery to an unknown/deleted subscription: HTTP ${o.response.status}, result=${JSON.stringify(o.result)}`);
}

console.log("\n### websub 0.7.1 (real HTTP server)");
{ const {WebSub}=await import("websub");
  const ws=new WebSub({callbackURL:"http://127.0.0.1:18931/cb",secret:"master"});
  let fed=[]; ws.on("feed",(h,t,b)=>fed.push(b));
  await new Promise(r=>{ws.listen(18931,"127.0.0.1",r)});
  const hs=createHmac("sha1","master").update(topic,"utf8").digest("hex"); // per-topic secret the library gave to the hub
  const url=`http://127.0.0.1:18931/cb?topic=${encodeURIComponent(topic)}&hub=${encodeURIComponent(hub)}`;
  for(const [n,f] of cases){
    const hdr=f?{"x-hub-signature":f(hs,"sha1")}:{};
    const r=await fetch(url,{method:"POST",headers:{"content-type":"application/json",...hdr},body});
    console.log(`${n}: HTTP ${r.status}`);
  }
  await new Promise(r=>setTimeout(r,200));
  console.log("feed events delivered to the application:",fed.length);
  process.exit(0);
}
