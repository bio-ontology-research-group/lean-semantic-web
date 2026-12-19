import {run} from './common.mjs';
// a two-step exchange where each step waits for the client; each call to process() is one POST
const steps={a:{nextStep:'b'},b:{}};
const ex={};
let n=0; const inputRequired=()=>{ return (n++%1===0) && !globalThis.__proceed; };
await run('A. exchange waiting for client input, 3 POSTs with nothing new', {a:{nextStep:'b'},b:{}}, {inputRequired:()=>true, calls:3});
await run('B. step that completes immediately, then a 2nd POST to the completed exchange', {a:{}}, {calls:2});
await run('C. two steps, no input needed (a->b), single POST', {a:{nextStep:'b'},b:{}});
