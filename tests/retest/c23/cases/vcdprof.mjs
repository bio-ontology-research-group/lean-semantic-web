import {wf,compile} from './vcdload.mjs';
const validate=compile({schema:wf.oid4vpClientProfiles()});
for(const [label,v] of [
 ['clientProfiles: profile with createAuthorizationRequest only',{p1:{createAuthorizationRequest:'x'}}],
 ['clientProfiles: profile with authorizationRequest only',{p1:{authorizationRequest:{client_id:'c'}}}],
 ['clientProfiles: profile with both',{p1:{createAuthorizationRequest:'x',authorizationRequest:{client_id:'c'}}}],
 ['clientProfiles: profile with neither',{p1:{client_id:'c'}}]]){ const r=validate(v); console.log(label.padEnd(66),'->',r.valid?'ACCEPTED':'REJECTED'); }
