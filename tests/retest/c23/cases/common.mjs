import './reg.mjs';
export const {ExchangeProcessor}=await import('@bedrock/vc-delivery/lib/ExchangeProcessor.js');
export const H=await import('@bedrock/vc-delivery/lib/helpers.js');
export const future=()=>new Date(Date.now()+3600e3).toISOString();
export async function run(label, steps, {inputRequired, start='a', expires=future(), variables={}, issue, calls=1}={}){
  const workflow={id:'https://example.com/workflows/w1',steps};
  const exchange={id:'ex1',state:'pending',sequence:0,variables,step:start,expires};
  const meta={created:Date.now(),updated:Date.now()};
  for(let i=1;i<=calls;i++){
    const p=new ExchangeProcessor({workflow,exchangeRecord:{exchange,meta},inputRequired,issue});
    try{ const r=await p.process(); console.log(label,`(call ${i}) => response`,JSON.stringify(r),'| state',exchange.state,'step',exchange.step,'sequence',exchange.sequence);}
    catch(e){ console.log(label,`(call ${i}) => ERROR`,e.name,JSON.stringify(e.message),'httpStatus',e.details?.httpStatusCode); break;}
  }
  return exchange;
}
