// NWX-13: ACP 6.4 satisfied policy, allOf-only policy (spec 4.3.1 style): Matchers B and C both match the context.
import { applyPolicy } from '@solid/access-control-policy';
const ctx = { agent: 'https://alice.example/#me', client: undefined, issuer: undefined, vc: undefined };
const matcherAny = { agent: ['https://alice.example/#me'], client: [], issuer: [], vc: [] };
const B = matcherAny, C = matcherAny, D = { ...matcherAny, agent: ['https://bob.example/#me'] };
const pol = (allOf, anyOf, noneOf) => ({ allOf, anyOf, noneOf });
console.log('allOf-only {B,C}, both match      ->', applyPolicy(pol([B,C],[],[]), ctx));
console.log('anyOf-only {B}                    ->', applyPolicy(pol([],[B],[]), ctx));
console.log('allOf {B} + anyOf {D unmatched}   ->', applyPolicy(pol([B],[D],[]), ctx));
// literal reading of the iff text of 6.4
const lit = (p, sat) => (p.allOf.length + p.anyOf.length > 0) && p.allOf.every(sat) && p.anyOf.some(sat) && !p.noneOf.some(sat);
const sat = m => m.agent[0] === ctx.agent;
console.log('LITERAL 6.4 text, allOf-only {B,C} ->', lit(pol([B,C],[],[]), sat));
// the pseudocode of 6.4.2, transcribed verbatim (Sets as in the JS pseudocode)
function isSatisfiedPolicy(policy, isSat) {
  for (const matcher of policy.noneOfMatchers) if (isSat(matcher)) return false;
  for (const matcher of policy.allOfMatchers) if (!isSat(matcher)) return false;
  for (const matcher of policy.anyOfMatchers) if (isSat(matcher)) return true;
  return policy.allOfMatchers.size !== 0 && policy.anyOfMatchers === 0;
}
console.log('PSEUDOCODE 6.4.2, allOf-only {B,C} ->', isSatisfiedPolicy({noneOfMatchers:new Set(), allOfMatchers:new Set([B,C]), anyOfMatchers:new Set()}, sat));
