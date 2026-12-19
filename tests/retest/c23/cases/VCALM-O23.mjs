import {run} from './common.mjs';
const VPR={query:[{type:'DIDAuthentication'}],challenge:'c1'};
const both={verifiablePresentationRequest:VPR, redirectUrl:'https://example.com/done'};
await run('A. one step with verifiablePresentationRequest and redirectUrl, client input needed', {a:both}, {inputRequired:()=>true});
await run('B. same step, no client input needed', {a:both});
