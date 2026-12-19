// @solid/access-control-policy 1.0.0 (existing install, read-only), driven with plain policy objects
import { applyPolicy, allowAccessModes } from '<work>/newdefects/new-web/npm/node_modules/@solid/access-control-policy/dist/mod.js';
const ACP='http://www.w3.org/ns/solid/acp#', ACL='http://www.w3.org/ns/auth/acl#';
const M=(o)=>({iri:'urn:m',agent:[],client:[],issuer:[],vc:[],...o});
const P=(o)=>({iri:'urn:p',allOf:[],anyOf:[],noneOf:[],allow:[],deny:[],...o});
const ctx={target:'https://pod.example/x',agent:'https://alice.example/#me',client:'https://app.example/id',issuer:'https://idp.example/'};
console.log('== SOLID-AUTH-O2: policy with only allOf matchers, all of them satisfied');
const mA=M({agent:[ctx.agent]}), mB=M({client:[ctx.client]});
console.log('library applyPolicy(allOf=[A,B], anyOf=[])      ->', applyPolicy(P({allOf:[mA,mB]}),ctx));
// 6.4 text read literally: needs "at least one of its acp:anyOf Matchers is satisfied"
const sat=m=>true;
const literal=(p)=>(p.allOf.length+p.anyOf.length>0)&&p.allOf.every(sat)&&p.anyOf.some(sat)&&!p.noneOf.some(sat);
console.log('6.4 bullets read literally (no anyOf -> false)  ->', literal(P({allOf:[mA,mB]})));
console.log('== SOLID-AUTH-O10: IRI equality, case differs (clientApplicationY vs ClientApplicationY)');
const ex='http://example.org/';
const c2={target:ex+'x',agent:ex+'alice',client:ex+'clientApplicationY',issuer:ex+'identityProviderZ'};
console.log('matcher client ex:clientApplicationY ->', applyPolicy(P({anyOf:[M({client:[ex+'clientApplicationY']})]}),c2));
console.log('matcher client ex:ClientApplicationY ->', applyPolicy(P({anyOf:[M({client:[ex+'ClientApplicationY']})]}),c2));
console.log('matcher issuer ex:IdentityProviderZ  ->', applyPolicy(P({anyOf:[M({issuer:[ex+'IdentityProviderZ']})]}),c2));
console.log('== SOLID-AUTH-O11: context with two clients (spec 3.1.1) and target attribute');
try{ console.log('context.client = [c1,c2], matcher client c1 ->', applyPolicy(P({anyOf:[M({client:[ex+'client1']})]}),{...c2,client:[ex+'client1',ex+'client2']})); }catch(e){console.log('error',e.message)}
try{ console.log('context.client = [c1,c2], matcher client PublicClient ->', applyPolicy(P({anyOf:[M({client:[ACP+'PublicClient']})]}),{...c2,client:[ex+'client1',ex+'client2']})); }catch(e){console.log('error',e.message)}
const mT={...M({agent:[ACP+'PublicAgent']}),target:[ex+'other']};
console.log('matcher with agent=PublicAgent plus a (non-library) target attribute naming another resource ->', applyPolicy(P({anyOf:[mT]}),c2));
console.log('matcher with ONLY a target attribute ->', applyPolicy(P({anyOf:[{iri:'urn:m',agent:[],client:[],issuer:[],vc:[],target:[ex+'x']}]}),c2));
console.log('== SOLID-AUTH-O14: acp:vc');
console.log('matcher vc [ex:FamilyMember], context.vc = [ex:FamilyMember] (a type IRI only, nothing verified) ->', applyPolicy(P({anyOf:[M({vc:[ex+'FamilyMember']})]}),{...c2,vc:[ex+'FamilyMember']}));
console.log('matcher vc [ex:FamilyMember], context.vc = [ex:Other] ->', applyPolicy(P({anyOf:[M({vc:[ex+'FamilyMember']})]}),{...c2,vc:[ex+'Other']}));
console.log('matcher vc [ex:FamilyMember], context.vc absent ->', applyPolicy(P({anyOf:[M({vc:[ex+'FamilyMember']})]}),c2));
