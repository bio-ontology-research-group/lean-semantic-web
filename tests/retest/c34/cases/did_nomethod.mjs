// VC-EXTRAS-O5: DID Resolution 5.1.1 step 2 - no resolver for the DID's method.
// (1) did-resolver 6.0.0 (DIF), (2) did-url-dereferencer (GoPlausible, commit 64bae9c), a dereferencing library for section 5
import {Resolver} from 'did-resolver';
import {dereference} from '<work>/newdefects/new-vc/dl/dud/lib/index.js';
const show = (l, x) => console.log(l, '->', JSON.stringify(x, (k, v) => (k === 'stack' ? undefined : v)).slice(0, 500));
const r = new Resolver({});   // no method registered
show('[did-resolver] resolve did:nosuchmethod:abc', await r.resolve('did:nosuchmethod:abc'));
for (const url of ['did:nosuchmethod:abc#key-1', 'did:nosuchmethod:abc/some/path']) {
  const o = await dereference(url, {resolvers: {byMethod: {}}, random: () => 0, fetch: {enabled: false}, safety: 'literal'});
  show(`[did-url-dereferencer] dereference ${url}`, {status: o.status, error: o.error && {name: o.error.name, message: o.error.message}, trace: o.trace?.map(t => t.step ?? t.name ?? Object.keys(t))});
}
