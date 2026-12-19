// Runs the REAL storage get() of @bedrock/vc-delivery (no stand-in for it); only the MongoDB collection object is replaced by a one-record fake
import * as database from '@bedrock/mongodb';
const ex=await import('@bedrock/vc-delivery/lib/storage/exchanges.js');
const H=await import('@bedrock/vc-delivery/lib/helpers.js'); const WID='https://example.com/workflows/'+await H.generateRandom();
const mk=(expires)=>({localWorkflowId:'w1',meta:{created:Date.now(),updated:Date.now(),expires:new Date(expires)},exchange:{id:'ex1',state:'active',sequence:3,expires,variables:'{}'}});
let rec; database.collections['vc-exchange']={findOne:async()=>rec,updateOne:async()=>{}};
for(const [label,expires] of [['expires 1 hour ago',new Date(Date.now()-3600e3).toISOString()],['expires in 1 hour',new Date(Date.now()+3600e3).toISOString()]]){
  rec=mk(expires);
  try{ const r=await ex.get({workflowId:WID,id:'ex1'}); console.log(label,'=> get() returns exchange',r.exchange.id,'state',r.exchange.state);}
  catch(e){console.log(label,'=> get() ERROR',e.name,JSON.stringify(e.message),'httpStatus',e.details?.httpStatusCode);}
}
rec=mk(new Date(Date.now()-3600e3).toISOString());
try{ const r=await ex.get({workflowId:WID,id:'ex1',allowExpired:true}); console.log('expired, allowExpired:true => get() returns exchange',r.exchange.id);}catch(e){console.log('ERR',e.message)}
