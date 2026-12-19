import {run} from './common.mjs';
const past=new Date(Date.now()-3600e3).toISOString();
await run('A. POST to an exchange whose "expires" is one hour in the past (processor level)', {a:{}}, {expires:past});
await run('B. same, exchange needs client input', {a:{}}, {expires:past, inputRequired:()=>true});
await run('C. control: "expires" one hour in the future', {a:{}});
