// vc-extras Obs 6 (NVCX-12): DID Resolution 5.3 step 2, "Append the pathExtension to the path part of the serviceEndpoint".
// Implementation: did-url-dereferencer (library built from commit 64bae9c), network fetching disabled.
import {dereference, functionResolver} from '../dud/lib/index.js';
const DID = 'did:example:123';
const MODE = process.argv[2] ?? 'literal';   // 'literal' = exact 5.3 text; 'strict' = library default (adds hardening checks)
const mk = (service) => ({resolvers: {byMethod: {example: functionResolver(() => ({
  didResolutionMetadata: {contentType: 'application/did'},
  didDocument: {'@context': ['https://www.w3.org/ns/did/v1.1'], id: DID, service: [service]},
  didDocumentMetadata: {}}))}}, random: () => 0, fetch: {enabled: false}, safety: MODE});
const cases = [
  ['endpoint without trailing slash', {id: '#f', type: 'PathHandler', path: '/', serviceEndpoint: 'https://example.com/files'}, DID + '/a.png'],
  ['endpoint with trailing slash   ', {id: '#f', type: 'PathHandler', path: '/', serviceEndpoint: 'https://example.com/files/'}, DID + '/a.png'],
  ['path /images, endpoint with /  ', {id: '#f', type: 'PathHandler', path: '/images', serviceEndpoint: 'https://example.com/img/'}, DID + '/images/a.png'],
  ['path /imagesx (prefix, no slash)', {id: '#f', type: 'PathHandler', path: '/images', serviceEndpoint: 'https://example.com/img'}, DID + '/imagesx'],
];
for(const [label, svc, url] of cases) {
  const o = await dereference(url, mk(svc));
  const urls = o.trace?.flatMap(t => t.data?.resourceUrls ?? []) ?? [];
  console.log(`[${MODE}]`, label, '|', url, '->', o.status, o.error ? o.error.name : urls.join(' '));
}
