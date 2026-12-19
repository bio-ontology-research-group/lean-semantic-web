// VC-SCHEMA-BARCODES-O8: expand Example 17 (credentialSchema.id = "multiple-credential-schema-test") to RDF with jsonld.js
import fs from 'node:fs';
import jsonld from 'jsonld';
import {contexts} from '@digitalbazaar/credentials-context';
const file = process.argv[2];
const doc = JSON.parse(fs.readFileSync(new URL('./' + file, import.meta.url)));
const documentLoader = async url => {
  const c = contexts.get(url);
  if (!c) throw new Error('offline: no context ' + url);
  return {contextUrl: null, documentUrl: url, document: c};
};
const nq = await jsonld.toRDF(doc, {format: 'application/n-quads', documentLoader});
console.log(nq.trim());
const exp = await jsonld.expand(doc, {documentLoader});
console.log('--- expanded credentialSchema node:');
console.log(JSON.stringify(exp[0]['https://www.w3.org/2018/credentials#credentialSchema'], null, 1));
